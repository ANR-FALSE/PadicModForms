/*
 * Table of contents as a single list, as in the Read the Docs Sphinx theme: Verso shows the
 * chapters in one box and the contents of the current chapter in a second one below it. This
 * script moves the sections of the current chapter under its entry and removes the second box.
 * Depending on the Verso version, the second box is a table of sections or a list of headings
 * and documented declarations, of which only the top-level headings are kept.
 */
(function () {
  const tocs = document.querySelector("#toc .split-tocs");
  if (!tocs) return;
  const book = tocs.querySelector(":scope > .split-toc.book");
  const locals = tocs.querySelectorAll(":scope > .split-toc:not(.book)");
  if (!book || locals.length !== 1) return;
  const current = book.querySelector("tr.current");
  if (!current) return;
  let rows = Array.from(locals[0].querySelectorAll("table tr"));
  if (rows.length === 0) {
    rows = Array.from(locals[0].querySelectorAll(":scope > ol > li > .header.head-1 > a"),
      (link) => {
        const row = document.createElement("tr");
        const cell = document.createElement("td");
        cell.append(link.cloneNode(true));
        row.append(cell);
        return row;
      });
  }
  let after = current;
  for (const row of rows) {
    row.classList.add("toc-section");
    after.after(row);
    after = row;
  }
  locals[0].remove();
})();

/*
 * Search field at the top of the table of contents, as in the theme. Verso's search script
 * builds the field when the page has loaded and puts it in the header; it is moved as soon as
 * it appears.
 */
(function () {
  const toc = document.getElementById("toc");
  if (!toc) return;
  const box = document.createElement("div");
  box.className = "toc-search";
  const move = () => {
    const search = document.getElementById("search-wrapper");
    if (!search) return false;
    box.append(search);
    (toc.querySelector(":scope > .first") ?? toc).prepend(box);
    return true;
  };
  if (move()) return;
  const observer = new MutationObserver(() => {
    if (move()) observer.disconnect();
  });
  observer.observe(document.body, { childList: true, subtree: true });
  window.addEventListener("load", () => setTimeout(() => observer.disconnect(), 0));
})();
