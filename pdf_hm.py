"""
PDF HM - yengil PDF ko'rish va tahrirlash dasturi (Windows uchun)
Kutubxonalar: PySide6 (oyna/interfeys) + PyMuPDF (PDF bilan ishlash)
"""
import os
import sys
import threading
from collections import OrderedDict

try:
    import pymupdf as fitz
except ImportError:  # eski versiyalar
    import fitz

from PySide6.QtCore import (Qt, Signal, QPointF, QRectF, QTimer, QRunnable,
                            QThreadPool)
from PySide6.QtGui import (QAction, QActionGroup, QColor, QIcon, QImage,
                           QKeySequence, QPainter, QPen, QPixmap, QPolygonF)
from PySide6.QtPrintSupport import QPrintDialog, QPrinter
from PySide6.QtWidgets import (QAbstractScrollArea, QApplication, QColorDialog,
                               QComboBox, QDialog, QFileDialog, QInputDialog,
                               QLabel, QLineEdit, QMainWindow, QMessageBox,
                               QSpinBox, QSplitter, QTabWidget, QToolBar,
                               QLineEdit as _LE)

APP_NAME = "PDF HM"
HIGHLIGHT_RGB = (1.0, 0.92, 0.23)

STYLE = """
QWidget { background:#2b2b2b; color:#eaeaea; font-family:'Segoe UI'; font-size:10pt; }
QToolBar { background:#333333; border:none; padding:4px; spacing:2px; }
QToolBar::separator { background:#555; width:1px; margin:4px 6px; }
QToolButton { background:transparent; border:none; padding:5px 8px; border-radius:5px; }
QToolButton:hover { background:#4a4a4a; }
QToolButton:checked { background:#0f6cbd; color:white; }
QLineEdit, QSpinBox, QComboBox { background:#1f1f1f; border:1px solid #555;
    border-radius:4px; padding:3px 6px; }
QTabWidget::pane { border:none; }
QTabBar::tab { background:#262626; padding:7px 14px; border-top-left-radius:6px;
    border-top-right-radius:6px; margin-right:2px; max-width:220px; }
QTabBar::tab:selected { background:#3a3a3a; }
QTabBar::tab:hover { background:#333; }
QStatusBar { background:#252525; }
QSplitter::handle { background:#444; width:3px; }
QScrollBar:vertical { background:#2b2b2b; width:14px; }
QScrollBar::handle:vertical { background:#6a6a6a; min-height:30px; border-radius:5px; margin:2px; }
QScrollBar:horizontal { background:#2b2b2b; height:14px; }
QScrollBar::handle:horizontal { background:#6a6a6a; min-width:30px; border-radius:5px; margin:2px; }
QScrollBar::add-line, QScrollBar::sub-line { width:0; height:0; }
QMessageBox, QDialog { background:#2b2b2b; }
QPushButton { background:#3d3d3d; border:1px solid #555; padding:5px 14px; border-radius:4px; }
QPushButton:hover { background:#4a4a4a; }
"""


def locked(fn):
    def wrap(self, *a, **k):
        with self.lock:
            return fn(self, *a, **k)
    wrap.__name__ = fn.__name__
    return wrap


class RenderTask(QRunnable):
    """Sahifani fon oqimida chizadi (oyna qotib qolmasligi uchun)."""

    def __init__(self, view, i, zoom, gen):
        super().__init__()
        self.view, self.i, self.zoom, self.gen = view, i, zoom, gen

    def run(self):
        v = self.view
        try:
            if v.closed or self.gen != v.gen or not v.near_visible(self.i):
                v.pending.discard((self.i, round(self.zoom, 3)))
                return
            with v.lock:
                if v.closed:
                    return
                pix = v.doc[self.i].get_pixmap(matrix=fitz.Matrix(self.zoom, self.zoom),
                                               alpha=False)
                img = QImage(pix.samples, pix.width, pix.height, pix.stride,
                             QImage.Format_RGB888).copy()
            v.rendered.emit(self.i, self.zoom, self.gen, img)
        except Exception:
            pass


# ----------------------------------------------------------------------------
# PDF ko'rinishi (faqat ko'rinib turgan sahifalar chiziladi -> tez va yengil)
# ----------------------------------------------------------------------------
class PdfView(QAbstractScrollArea):
    pageChanged = Signal(int)
    zoomChanged = Signal(float)
    modified = Signal()
    rendered = Signal(int, float, int, object)

    GAP = 12
    MARGIN = 16

    def __init__(self, doc, path):
        super().__init__()
        self.doc = doc
        self.path = path
        self.dirty = False
        self.zoom = 1.0
        self.tool = "select"
        self.color = QColor("#e53935")
        self.width = 3.0
        self.cache = OrderedDict()
        self.cache_bytes = 0
        self.lock = threading.RLock()
        self.pending = set()
        self.gen = 0
        self.closed = False
        self.pool = QThreadPool()
        self.pool.setMaxThreadCount(1)
        self.rendered.connect(self._on_rendered)
        self.undo_stack = []
        self.cur = 0
        self.hits = []
        self.hit_idx = -1
        self._stroke_page = None
        self._stroke = []
        self._drag_page = None
        self._drag_a = None
        self._drag_b = None
        self.setFocusPolicy(Qt.StrongFocus)
        self.verticalScrollBar().valueChanged.connect(self._on_scroll)
        self.verticalScrollBar().setSingleStep(40)
        self.relayout()

    # ---- joylashuv -------------------------------------------------------
    def relayout(self):
        self.sizes, self.offs = [], []
        y = self.MARGIN
        with self.lock:
            rects = [self.doc[i].rect for i in range(len(self.doc))]
        for r in rects:
            w, h = r.width * self.zoom, r.height * self.zoom
            self.sizes.append((w, h))
            self.offs.append(y)
            y += h + self.GAP
        self.total = y - self.GAP + self.MARGIN
        self.maxw = max((s[0] for s in self.sizes), default=0)
        self._update_bars()
        self.viewport().update()

    def _update_bars(self):
        vp = self.viewport().size()
        vb, hb = self.verticalScrollBar(), self.horizontalScrollBar()
        vb.setRange(0, max(0, int(self.total - vp.height())))
        vb.setPageStep(vp.height())
        hb.setRange(0, max(0, int(self.maxw + 2 * self.MARGIN - vp.width())))
        hb.setPageStep(vp.width())

    def resizeEvent(self, e):
        super().resizeEvent(e)
        self._update_bars()

    def page_x(self, i):
        avail = max(self.viewport().width(), self.maxw + 2 * self.MARGIN)
        return (avail - self.sizes[i][0]) / 2 - self.horizontalScrollBar().value()

    # ---- chizish ---------------------------------------------------------
    def near_visible(self, i, margin=1):
        v = self.verticalScrollBar().value()
        vh = self.viewport().height()
        top = self.offs[i]
        return top + self.sizes[i][1] >= v - margin * vh and top <= v + vh * (1 + margin)

    def render(self, i):
        """Tayyor rasm bo'lsa qaytaradi, bo'lmasa fonda chizishni boshlaydi."""
        z = round(self.zoom, 3)
        key = (i, z)
        if key in self.cache:
            self.cache.move_to_end(key)
            return self.cache[key]
        if (i, z) not in self.pending:
            self.pending.add((i, z))
            self.pool.start(RenderTask(self, i, self.zoom, self.gen))
        # vaqtincha: boshqa zoomdagi eski rasm (bo'lsa)
        for k in reversed(self.cache):
            if k[0] == i:
                return self.cache[k]
        return None

    def _on_rendered(self, i, zoom, gen, img):
        key = (i, round(zoom, 3))
        self.pending.discard(key)
        if gen != self.gen:
            return
        if key not in self.cache:
            self.cache[key] = img
            self.cache_bytes += img.sizeInBytes()
        while self.cache_bytes > 220 * 1024 * 1024 and len(self.cache) > 4:
            _, old = self.cache.popitem(last=False)
            self.cache_bytes -= old.sizeInBytes()
        self.viewport().update()

    def clear_cache(self):
        self.gen += 1
        self.cache.clear()
        self.cache_bytes = 0
        self.pending.clear()

    def shutdown(self):
        self.closed = True
        self.gen += 1
        self.pool.clear()
        self.pool.waitForDone(3000)
        with self.lock:
            try:
                self.doc.close()
            except Exception:
                pass

    def invalidate(self, pn):
        for k in [k for k in self.cache if k[0] == pn]:
            self.cache_bytes -= self.cache[k].sizeInBytes()
            del self.cache[k]
        self.gen += 1  # eski fon vazifalari natijasi tashlab yuboriladi
        self.pending.clear()

    def paintEvent(self, e):
        p = QPainter(self.viewport())
        p.fillRect(self.viewport().rect(), QColor("#525659"))
        v = self.verticalScrollBar().value()
        vh = self.viewport().height()
        for i in range(len(self.offs)):
            top = self.offs[i] - v
            w, h = self.sizes[i]
            if top + h < 0:
                continue
            if top > vh:
                break
            x = self.page_x(i)
            img = self.render(i)
            if img is not None:
                p.drawImage(QRectF(x, top, w, h), img)
            else:
                p.fillRect(QRectF(x, top, w, h), QColor("white"))
            # qidiruv natijalari
            for k, (pn, r) in enumerate(self.hits):
                if pn == i:
                    col = QColor(255, 140, 0, 120) if k == self.hit_idx else QColor(255, 235, 59, 110)
                    p.fillRect(QRectF(x + r.x0 * self.zoom, top + r.y0 * self.zoom,
                                      r.width * self.zoom, r.height * self.zoom), col)
            # hozir chizilayotgan chiziq
            if self._stroke_page == i and len(self._stroke) > 1:
                pen = QPen(self.color, self.width * self.zoom, Qt.SolidLine, Qt.RoundCap, Qt.RoundJoin)
                p.setPen(pen)
                p.setRenderHint(QPainter.Antialiasing)
                p.drawPolyline(QPolygonF([QPointF(x + q.x * self.zoom, top + q.y * self.zoom)
                                          for q in self._stroke]))
            # belgilash to'rtburchagi
            if self._drag_page == i and self._drag_a and self._drag_b:
                a, b = self._drag_a, self._drag_b
                r = QRectF(QPointF(x + a.x * self.zoom, top + a.y * self.zoom),
                           QPointF(x + b.x * self.zoom, top + b.y * self.zoom)).normalized()
                p.fillRect(r, QColor(255, 235, 59, 90))
                p.setPen(QPen(QColor(255, 193, 7), 1))
                p.drawRect(r)
        p.end()
        self._prefetch()

    def _prefetch(self):
        n = self.page_at()
        for j in (n + 1, n + 2, n - 1):
            if 0 <= j < len(self.doc) and self.near_visible(j, 0.5):
                z = round(self.zoom, 3)
                if (j, z) not in self.cache and (j, z) not in self.pending \
                        and len(self.pending) < 4:
                    self.pending.add((j, z))
                    self.pool.start(RenderTask(self, j, self.zoom, self.gen))

    # ---- joriy sahifa / aylantirish --------------------------------------
    def _on_scroll(self, v):
        n = self.page_at(v)
        if n != self.cur:
            self.cur = n
            self.pageChanged.emit(n)
        self.viewport().update()

    def page_at(self, v=None):
        if v is None:
            v = self.verticalScrollBar().value()
        probe = v + self.viewport().height() * 0.35
        n = 0
        for i, o in enumerate(self.offs):
            if o <= probe:
                n = i
            else:
                break
        return n

    def go_to_page(self, n):
        n = max(0, min(n, len(self.doc) - 1))
        self.verticalScrollBar().setValue(int(self.offs[n] - self.MARGIN))

    # ---- zoom --------------------------------------------------------------
    def set_zoom(self, z):
        z = max(0.25, min(5.0, z))
        if abs(z - self.zoom) < 1e-4:
            return
        n = self.cur
        frac = (self.verticalScrollBar().value() - self.offs[n]) / max(1, self.sizes[n][1])
        self.zoom = z
        self.clear_cache()
        self.relayout()
        self.verticalScrollBar().setValue(int(self.offs[n] + frac * self.sizes[n][1]))
        self.zoomChanged.emit(self.zoom)

    def fit_width(self):
        if not len(self.doc):
            return
        w0 = self.doc[self.cur].rect.width
        avail = self.viewport().width() - 2 * self.MARGIN
        self.set_zoom(avail / w0)

    def wheelEvent(self, e):
        if e.modifiers() & Qt.ControlModifier:
            self.set_zoom(self.zoom * (1.1 if e.angleDelta().y() > 0 else 1 / 1.1))
            e.accept()
        else:
            super().wheelEvent(e)

    def keyPressEvent(self, e):
        vb = self.verticalScrollBar()
        k = e.key()
        if k == Qt.Key_PageDown:
            vb.setValue(vb.value() + vb.pageStep())
        elif k == Qt.Key_PageUp:
            vb.setValue(vb.value() - vb.pageStep())
        elif k == Qt.Key_Home:
            vb.setValue(0)
        elif k == Qt.Key_End:
            vb.setValue(vb.maximum())
        elif k == Qt.Key_Down:
            vb.setValue(vb.value() + 60)
        elif k == Qt.Key_Up:
            vb.setValue(vb.value() - 60)
        elif k in (Qt.Key_Plus, Qt.Key_Equal) and e.modifiers() & Qt.ControlModifier:
            self.set_zoom(self.zoom * 1.1)
        elif k == Qt.Key_Minus and e.modifiers() & Qt.ControlModifier:
            self.set_zoom(self.zoom / 1.1)
        else:
            super().keyPressEvent(e)

    # ---- asboblar ----------------------------------------------------------
    def set_tool(self, tool):
        self.tool = tool
        self.viewport().setCursor(Qt.ArrowCursor if tool == "select" else
                                  Qt.IBeamCursor if tool == "text" else Qt.CrossCursor)

    def _locate(self, pos):
        y = pos.y() + self.verticalScrollBar().value()
        for i, (o, (w, h)) in enumerate(zip(self.offs, self.sizes)):
            if o - self.GAP / 2 <= y <= o + h + self.GAP / 2:
                return i
        return None

    def _to_page(self, i, pos):
        x = (pos.x() - self.page_x(i)) / self.zoom
        y = (pos.y() + self.verticalScrollBar().value() - self.offs[i]) / self.zoom
        return fitz.Point(x, y)

    def mousePressEvent(self, e):
        self.setFocus()
        if e.button() != Qt.LeftButton or self.tool == "select":
            return
        pos = e.position()
        i = self._locate(pos)
        if i is None:
            return
        pt = self._to_page(i, pos)
        if self.tool == "draw":
            self._stroke_page, self._stroke = i, [pt]
        elif self.tool == "highlight":
            self._drag_page, self._drag_a, self._drag_b = i, pt, pt
        elif self.tool == "text":
            self._add_text(i, pt)
        elif self.tool == "eraser":
            self._erase(i, pt)

    def mouseMoveEvent(self, e):
        pos = e.position()
        if self._stroke_page is not None:
            self._stroke.append(self._to_page(self._stroke_page, pos))
            self.viewport().update()
        elif self._drag_page is not None:
            self._drag_b = self._to_page(self._drag_page, pos)
            self.viewport().update()

    def mouseReleaseEvent(self, e):
        if self._stroke_page is not None:
            self._commit_stroke()
        elif self._drag_page is not None:
            self._commit_highlight()

    # ---- tahrirlash ----------------------------------------------------------
    def _changed(self, pn):
        self.invalidate(pn)
        self.dirty = True
        self.modified.emit()
        self.viewport().update()

    def _rgb(self):
        return (self.color.redF(), self.color.greenF(), self.color.blueF())

    @locked
    def _commit_stroke(self):
        i, pts = self._stroke_page, self._stroke
        self._stroke_page, self._stroke = None, []
        if len(pts) == 1:
            pts = [pts[0], fitz.Point(pts[0].x + 0.5, pts[0].y + 0.5)]
        page = self.doc[i]
        dm = page.derotation_matrix
        real = [((q * dm).x, (q * dm).y) for q in pts]
        a = page.add_ink_annot([real])
        a.set_colors(stroke=self._rgb())
        a.set_border(width=self.width)
        a.update()
        self.undo_stack.append((i, a.xref))
        self._changed(i)

    @locked
    def _commit_highlight(self):
        i, a, b = self._drag_page, self._drag_a, self._drag_b
        self._drag_page = self._drag_a = self._drag_b = None
        page = self.doc[i]
        sel = (fitz.Rect(a, b).normalize()) * page.derotation_matrix
        sel.normalize()
        quads = [fitz.Rect(w[:4]).quad for w in page.get_text("words")
                 if fitz.Rect(w[:4]).intersects(sel)]
        if not quads:
            self.viewport().update()
            return
        ann = page.add_highlight_annot(quads=quads)
        ann.set_colors(stroke=HIGHLIGHT_RGB)
        ann.update()
        self.undo_stack.append((i, ann.xref))
        self._changed(i)

    def _add_text(self, i, pt):
        text, ok = QInputDialog.getMultiLineText(self, APP_NAME, "Matn kiriting:")
        text = text.replace("\u2018", "'").replace("\u2019", "'").replace("\u02bb", "'")
        if not ok or not text.strip():
            return
        fs = 14
        lines = text.split("\n")
        try:
            w = max(fitz.get_text_length(l, fontname="helv", fontsize=fs) for l in lines) + 14
        except Exception:
            w = max(len(l) for l in lines) * fs * 0.6 + 14
        h = fs * 1.35 * len(lines) + 10
        with self.lock:
            page = self.doc[i]
            rect = (fitz.Rect(pt.x, pt.y, pt.x + w, pt.y + h)) * page.derotation_matrix
            rect.normalize()
            a = page.add_freetext_annot(rect, text, fontsize=fs, fontname="helv",
                                        text_color=self._rgb())
        if a is None:
            QMessageBox.warning(self, APP_NAME, "Matnni bu yerga joylab bo'lmadi.")
            return
        self.undo_stack.append((i, a.xref))
        self._changed(i)

    @locked
    def _erase(self, i, pt):
        page = self.doc[i]
        p = pt * page.derotation_matrix
        tol = 8 / self.zoom
        for a in page.annots() or []:
            hit = False
            if a.type[0] == fitz.PDF_ANNOT_INK and a.vertices:
                for stroke in a.vertices:
                    pts = stroke if isinstance(stroke[0], (list, tuple)) else [stroke]
                    if any(abs(v[0] - p.x) < tol and abs(v[1] - p.y) < tol for v in pts):
                        hit = True
                        break
            else:
                hit = fitz.Rect(a.rect).contains(p)
            if hit:
                page.delete_annot(a)
                self._changed(i)
                return

    @locked
    def undo(self):
        while self.undo_stack:
            pn, xref = self.undo_stack.pop()
            page = self.doc[pn]
            for a in page.annots() or []:
                if a.xref == xref:
                    page.delete_annot(a)
                    self._changed(pn)
                    return

    @locked
    def rotate(self):
        for p in self.doc:
            p.set_rotation((p.rotation + 90) % 360)
        self.clear_cache()
        self.hits, self.hit_idx = [], -1
        self.dirty = True
        self.relayout()
        self.modified.emit()

    # ---- qidiruv ---------------------------------------------------------------
    @locked
    def search(self, text):
        self.hits, self.hit_idx = [], -1
        if text:
            for pn in range(len(self.doc)):
                page = self.doc[pn]
                for r in page.search_for(text):
                    self.hits.append((pn, (r * page.rotation_matrix).normalize()))
        if self.hits:
            self.step_hit(1)
        self.viewport().update()
        return len(self.hits)

    def step_hit(self, d):
        if not self.hits:
            return
        self.hit_idx = (self.hit_idx + d) % len(self.hits)
        pn, r = self.hits[self.hit_idx]
        y = self.offs[pn] + r.y0 * self.zoom - 120
        self.verticalScrollBar().setValue(int(max(0, y)))
        self.viewport().update()

    # ---- saqlash -----------------------------------------------------------------
    def save(self, path=None):
        path = path or self.path
        if not path:
            return False
        try:
            with self.lock:
                self.doc.save(path, deflate=True, encryption=fitz.PDF_ENCRYPT_KEEP)
        except Exception as ex:
            QMessageBox.critical(self, APP_NAME, f"Saqlab bo'lmadi:\n{ex}")
            return False
        self.path = path
        self.dirty = False
        self.modified.emit()
        return True


# ----------------------------------------------------------------------------
class Pane(QTabWidget):
    """Tablar guruhi (chap yoki o'ng oyna)."""

    def __init__(self, win):
        super().__init__()
        self.win = win
        self.setDocumentMode(True)
        self.setTabsClosable(True)
        self.setMovable(True)
        self.tabCloseRequested.connect(self.close_tab)
        self.currentChanged.connect(lambda _: win.sync())

    def add_view(self, view):
        idx = self.addTab(view, self.title_for(view))
        self.setCurrentIndex(idx)
        view.modified.connect(lambda v=view: self.win.retitle(v))
        view.pageChanged.connect(lambda _: self.win.sync())
        view.zoomChanged.connect(lambda _: self.win.sync())
        QTimer.singleShot(0, view.fit_width)

    @staticmethod
    def title_for(view):
        name = os.path.basename(view.path) if view.path else "Nomsiz"
        return name + (" •" if view.dirty else "")

    def retitle(self, view):
        i = self.indexOf(view)
        if i >= 0:
            self.setTabText(i, self.title_for(view))
            self.setTabToolTip(i, view.path or "")

    def close_tab(self, i):
        v = self.widget(i)
        if self.win.confirm_close(v):
            self.removeTab(i)
            v.shutdown()
            v.deleteLater()
            self.win.sync()


# ----------------------------------------------------------------------------
class MainWindow(QMainWindow):
    def __init__(self, files):
        super().__init__()
        self.setWindowTitle(APP_NAME)
        self.resize(1280, 820)
        self.setAcceptDrops(True)
        self.color = QColor("#e53935")
        self.width_pt = 3.0
        self.tool = "select"
        self._syncing = False

        self.paneA, self.paneB = Pane(self), Pane(self)
        self.split = QSplitter(Qt.Horizontal)
        self.split.addWidget(self.paneA)
        self.split.addWidget(self.paneB)
        self.paneB.hide()
        self.split.setChildrenCollapsible(False)
        self.setCentralWidget(self.split)
        self.active = self.paneA
        QApplication.instance().focusChanged.connect(self._on_focus)

        self._build_toolbar()
        self.statusBar().showMessage("Fayl ochish uchun Ctrl+O bosing yoki PDF faylni shu yerga tashlang.")
        for f in files:
            self.open_path(f)
        self.sync()

    # ---- toolbar -------------------------------------------------------------
    def _act(self, text, slot, shortcut=None, tip=None, checkable=False):
        a = QAction(text, self)
        a.setCheckable(checkable)
        if shortcut:
            a.setShortcut(QKeySequence(shortcut))
        if tip:
            a.setToolTip(tip + (f"  ({shortcut})" if shortcut else ""))
        a.triggered.connect(slot)
        return a

    def _build_toolbar(self):
        tb = QToolBar("Asboblar")
        tb.setMovable(False)
        tb.setToolButtonStyle(Qt.ToolButtonTextBesideIcon)
        self.addToolBar(tb)
        self.tb = tb

        tb.addAction(self._act("📂", self.cmd_open, "Ctrl+O", "PDF ochish"))
        tb.addAction(self._act("💾", self.cmd_save, "Ctrl+S", "Saqlash"))
        tb.addAction(self._act("💾…", self.cmd_save_as, "Ctrl+Shift+S", "Boshqa nom bilan saqlash"))
        tb.addSeparator()
        tb.addAction(self._act("↶", self.cmd_undo, "Ctrl+Z", "Oxirgi belgini bekor qilish"))
        tb.addSeparator()

        self.tool_group = QActionGroup(self)
        self.tool_actions = {}
        for key, text, tip in [
            ("select", "🖱 Ko'rish", "Faqat ko'rish"),
            ("draw", "✎ Chizish", "Erkin chizish"),
            ("highlight", "🖍 Belgilash", "Matnni sariq bilan belgilash (sudrab)"),
            ("text", "T Matn", "Sahifaga matn qo'shish (bosing)"),
            ("eraser", "⌫ O'chirgich", "Chizma/belgini o'chirish (bosing)"),
        ]:
            a = QAction(text, self, checkable=True)
            a.setToolTip(tip)
            a.triggered.connect(lambda _, k=key: self.set_tool(k))
            self.tool_group.addAction(a)
            tb.addAction(a)
            self.tool_actions[key] = a
        self.tool_actions["select"].setChecked(True)

        self.color_act = self._act("Rang", self.cmd_color, tip="Chizish/matn rangi")
        self._update_color_icon()
        tb.addAction(self.color_act)

        self.width_box = QComboBox()
        self.width_box.addItems(["Ingichka", "O'rta", "Qalin"])
        self.width_box.setCurrentIndex(1)
        self.width_box.currentIndexChanged.connect(self._on_width)
        tb.addWidget(self.width_box)
        tb.addSeparator()

        tb.addAction(self._act("−", self.cmd_zoom_out, "Ctrl+-", "Kichraytirish"))
        self.zoom_lbl = QLabel("100%")
        self.zoom_lbl.setMinimumWidth(48)
        self.zoom_lbl.setAlignment(Qt.AlignCenter)
        tb.addWidget(self.zoom_lbl)
        tb.addAction(self._act("+", self.cmd_zoom_in, "Ctrl++", "Kattalashtirish"))
        tb.addAction(self._act("↔", self.cmd_fit, "Ctrl+0", "Kenglikka moslash"))
        tb.addSeparator()

        self.page_spin = QSpinBox()
        self.page_spin.setMinimum(1)
        self.page_spin.setFixedWidth(64)
        self.page_spin.valueChanged.connect(self._on_page_spin)
        tb.addWidget(self.page_spin)
        self.page_total = QLabel(" / 0 ")
        tb.addWidget(self.page_total)
        tb.addAction(self._act("⟳", self.cmd_rotate, "Ctrl+R", "Sahifalarni 90° aylantirish"))
        tb.addSeparator()

        self.search_box = _LE()
        self.search_box.setPlaceholderText("Qidirish…")
        self.search_box.setFixedWidth(150)
        self.search_box.returnPressed.connect(self.cmd_search)
        tb.addWidget(self.search_box)
        tb.addAction(self._act("▲", lambda: self.cmd_step(-1), tip="Oldingi natija"))
        tb.addAction(self._act("▼", lambda: self.cmd_step(1), tip="Keyingi natija"))
        find = QAction(self)
        find.setShortcut(QKeySequence("Ctrl+F"))
        find.triggered.connect(lambda: (self.search_box.setFocus(), self.search_box.selectAll()))
        self.addAction(find)
        tb.addSeparator()

        self.split_act = self._act("◫", self.cmd_split, "Ctrl+Shift+D",
                                   "Ekranni ikkiga bo'lib, ikkita PDF ni yonma-yon ochish", checkable=True)
        tb.addAction(self.split_act)
        tb.addAction(self._act("📂→", lambda: self.cmd_open(other=True),
                               "Ctrl+Shift+O", "Faylni ikkinchi (yonma-yon) oynada ochish"))
        tb.addSeparator()
        tb.addAction(self._act("🖨", self.cmd_print, "Ctrl+P", "Chop etish"))
        tb.addAction(self._act("⛶", self.cmd_fullscreen, "F11", "To'liq ekran"))

        close = QAction(self)
        close.setShortcut(QKeySequence("Ctrl+W"))
        close.triggered.connect(lambda: self.active.close_tab(self.active.currentIndex())
                                if self.active.count() else None)
        self.addAction(close)

    def _update_color_icon(self):
        pm = QPixmap(16, 16)
        pm.fill(self.color)
        self.color_act.setIcon(QIcon(pm))

    # ---- yordamchi -------------------------------------------------------------
    def current(self):
        w = self.active.currentWidget()
        return w if isinstance(w, PdfView) else None

    def retitle(self, v):
        for p in (self.paneA, self.paneB):
            p.retitle(v)

    def all_views(self):
        out = []
        for p in (self.paneA, self.paneB):
            out += [p.widget(i) for i in range(p.count())]
        return out

    def _on_focus(self, old, new):
        w = new
        while w is not None:
            if isinstance(w, Pane):
                if w is not self.active:
                    self.active = w
                    self.sync()
                return
            w = w.parentWidget()

    def sync(self):
        v = self.current()
        self._syncing = True
        try:
            if v:
                self.page_spin.setEnabled(True)
                self.page_spin.setMaximum(len(v.doc))
                self.page_spin.setValue(v.cur + 1)
                self.page_total.setText(f" / {len(v.doc)} ")
                self.zoom_lbl.setText(f"{round(v.zoom * 100)}%")
                self.setWindowTitle(f"{os.path.basename(v.path or 'Nomsiz')} — {APP_NAME}")
            else:
                self.page_spin.setEnabled(False)
                self.page_total.setText(" / 0 ")
                self.setWindowTitle(APP_NAME)
        finally:
            self._syncing = False

    # ---- fayllar -----------------------------------------------------------------
    def open_path(self, path, pane=None):
        pane = pane or self.active
        try:
            with open(path, "rb") as f:
                data = f.read()
            doc = fitz.open(stream=data, filetype="pdf")
            while doc.needs_pass:
                pw, ok = QInputDialog.getText(self, APP_NAME, "PDF parol bilan himoyalangan.\nParolni kiriting:",
                                              QLineEdit.Password)
                if not ok:
                    return
                if not doc.authenticate(pw):
                    QMessageBox.warning(self, APP_NAME, "Parol noto'g'ri.")
        except Exception as ex:
            QMessageBox.critical(self, APP_NAME, f"Faylni ochib bo'lmadi:\n{ex}")
            return
        v = PdfView(doc, os.path.abspath(path))
        v.color, v.width = self.color, self.width_pt
        v.set_tool(self.tool)
        pane.add_view(v)
        pane.retitle(v)
        self.active = pane
        self.statusBar().clearMessage()

    def cmd_open(self, other=False):
        pane = self.active
        if other:
            if not self.split_act.isChecked():
                self.split_act.setChecked(True)
                self.cmd_split()
            pane = self.paneB if self.active is self.paneA else self.paneA
        files, _ = QFileDialog.getOpenFileNames(self, "PDF ochish", "", "PDF (*.pdf);;Hamma fayllar (*.*)")
        for f in files:
            self.open_path(f, pane)

    def cmd_save(self):
        v = self.current()
        if v:
            self.save_view(v)

    def save_view(self, v):
        if not v.path:
            return self.save_view_as(v)
        ok = v.save()
        if ok:
            self.statusBar().showMessage("Saqlandi ✓", 3000)
        return ok

    def save_view_as(self, v):
        p, _ = QFileDialog.getSaveFileName(self, "Boshqacha saqlash", v.path or "", "PDF (*.pdf)")
        if not p:
            return False
        if not p.lower().endswith(".pdf"):
            p += ".pdf"
        ok = v.save(p)
        if ok:
            self.retitle(v)
            self.statusBar().showMessage("Saqlandi ✓", 3000)
        return ok

    def cmd_save_as(self):
        v = self.current()
        if v:
            self.save_view_as(v)

    def confirm_close(self, v):
        if not v.dirty:
            return True
        name = os.path.basename(v.path or "Nomsiz")
        r = QMessageBox.question(self, APP_NAME, f"“{name}” o'zgartirilgan. Saqlansinmi?",
                                 QMessageBox.Save | QMessageBox.Discard | QMessageBox.Cancel)
        if r == QMessageBox.Save:
            return self.save_view(v)
        return r == QMessageBox.Discard

    def closeEvent(self, e):
        for v in self.all_views():
            if not self.confirm_close(v):
                e.ignore()
                return
            v.dirty = False
        e.accept()

    # ---- buyruqlar --------------------------------------------------------------
    def set_tool(self, key):
        self.tool = key
        for v in self.all_views():
            v.set_tool(key)

    def cmd_color(self):
        c = QColorDialog.getColor(self.color, self, "Rang tanlang")
        if c.isValid():
            self.color = c
            self._update_color_icon()
            for v in self.all_views():
                v.color = c

    def _on_width(self, i):
        self.width_pt = [1.5, 3.0, 6.0][i]
        for v in self.all_views():
            v.width = self.width_pt

    def cmd_undo(self):
        v = self.current()
        if v:
            v.undo()

    def cmd_zoom_in(self):
        v = self.current()
        if v:
            v.set_zoom(v.zoom * 1.15)

    def cmd_zoom_out(self):
        v = self.current()
        if v:
            v.set_zoom(v.zoom / 1.15)

    def cmd_fit(self):
        v = self.current()
        if v:
            v.fit_width()

    def cmd_rotate(self):
        v = self.current()
        if v:
            v.rotate()

    def _on_page_spin(self, n):
        v = self.current()
        if v and not self._syncing:
            v.go_to_page(n - 1)

    def cmd_search(self):
        v = self.current()
        if not v:
            return
        if v.hits and getattr(self, "_last_q", None) == self.search_box.text():
            v.step_hit(1)
            return
        self._last_q = self.search_box.text()
        n = v.search(self._last_q)
        self.statusBar().showMessage(f"{n} ta natija topildi" if n else "Hech narsa topilmadi", 4000)

    def cmd_step(self, d):
        v = self.current()
        if v:
            v.step_hit(d)

    def cmd_split(self):
        if self.split_act.isChecked():
            self.paneB.show()
            self.split.setSizes([1, 1])
            if self.paneB.count() == 0:
                self.active = self.paneB
                self.cmd_open()
                if self.paneB.count() == 0:
                    self.active = self.paneA
        else:
            while self.paneB.count():
                w = self.paneB.widget(0)
                self.paneB.removeTab(0)
                self.paneA.addTab(w, Pane.title_for(w))
            self.paneB.hide()
            self.active = self.paneA
        self.sync()

    def cmd_print(self):
        v = self.current()
        if not v:
            return
        printer = QPrinter(QPrinter.HighResolution)
        if QPrintDialog(printer, self).exec() != QDialog.Accepted:
            return
        painter = QPainter(printer)
        target = printer.pageLayout().paintRectPixels(printer.resolution())
        z = min(printer.resolution(), 200) / 72
        for i in range(len(v.doc)):
            if i:
                printer.newPage()
            pix = v.doc[i].get_pixmap(matrix=fitz.Matrix(z, z), alpha=False)
            img = QImage(pix.samples, pix.width, pix.height, pix.stride, QImage.Format_RGB888)
            sc = min(target.width() / img.width(), target.height() / img.height())
            w, h = img.width() * sc, img.height() * sc
            painter.drawImage(QRectF(target.x(), target.y(), w, h), img)
        painter.end()

    def cmd_fullscreen(self):
        self.showNormal() if self.isFullScreen() else self.showFullScreen()

    # ---- drag & drop ---------------------------------------------------------------
    def dragEnterEvent(self, e):
        if e.mimeData().hasUrls():
            e.acceptProposedAction()

    def dropEvent(self, e):
        for u in e.mimeData().urls():
            p = u.toLocalFile()
            if p.lower().endswith(".pdf"):
                self.open_path(p)


def main():
    app = QApplication(sys.argv)
    app.setApplicationName(APP_NAME)
    app.setStyle("Fusion")
    app.setStyleSheet(STYLE)
    win = MainWindow([a for a in sys.argv[1:] if os.path.isfile(a)])
    win.show()
    sys.exit(app.exec())


if __name__ == "__main__":
    main()
