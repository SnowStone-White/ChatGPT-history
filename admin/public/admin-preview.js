const maxPreviewLength = 200_000;
const inlineTokens = /\x60([^\x60\n]{1,2048})\x60|\*\*([^*\n]{1,2048})\*\*|!\[([^\]\n]{0,512})\]\(([^)\n]{1,2048})\)|\[([^\]\n]{1,512})\]\(([^)\s]{1,2048})\)/g;

function element(tag, text) {
  const node = document.createElement(tag);
  if (text !== undefined) node.textContent = text;
  return node;
}

function appendInline(target, text) {
  let end = 0;
  for (const token of text.matchAll(inlineTokens)) {
    target.append(text.slice(end, token.index));
    end = token.index + token[0].length;
    const [, code, bold, image, , label, href] = token;
    if (code !== undefined) target.append(element("code", code));
    else if (bold !== undefined) target.append(element("strong", bold));
    else if (image !== undefined) target.append(element("span", image ? "[图片：" + image + "]" : "[图片]"));
    else if (/^https?:\/\//i.test(href)) {
      const link = element("a", label);
      link.href = href;
      link.target = "_blank";
      link.rel = "noopener noreferrer";
      target.append(link);
    } else {
      target.append(label);
    }
  }
  target.append(text.slice(end));
}

function flushParagraph(target, lines) {
  if (!lines.length) return;
  const paragraph = element("p");
  appendInline(paragraph, lines.join("\n"));
  target.append(paragraph);
  lines.length = 0;
}

function appendCode(target, lines) {
  const block = element("pre");
  block.append(element("code", lines.join("\n")));
  target.append(block);
}

export function renderPreview(target, markdown) {
  target.replaceChildren();
  if (!markdown.trim()) {
    target.append(element("p", "笔记还没有正文。"));
    return;
  }

  const output = document.createDocumentFragment();
  const lines = markdown.slice(0, maxPreviewLength).split(/\r?\n/);
  const paragraph = [];
  let list = null;
  let opening = null;
  let code = [];

  for (const line of lines) {
    const fence = line.match(/^\s{0,3}(\x60{3,}|~{3,})(.*)$/);
    if (opening) {
      if (fence && fence[1][0] === opening[0] && fence[1].length >= opening.length && !fence[2].trim()) {
        appendCode(output, code);
        opening = null;
        code = [];
      } else {
        code.push(line);
      }
      continue;
    }

    const item = line.match(/^\s{0,3}([-+*]|\d+[.)])\s+(.+)$/);
    if (item) {
      flushParagraph(output, paragraph);
      const tag = /^\d/.test(item[1]) ? "ol" : "ul";
      if (!list || list.localName !== tag) {
        list = element(tag);
        output.append(list);
      }
      const entry = element("li");
      appendInline(entry, item[2]);
      list.append(entry);
      continue;
    }
    list = null;

    const heading = line.match(/^\s{0,3}(#{1,6})\s+(.+)$/);
    const quote = line.match(/^\s{0,3}>\s?(.*)$/);
    if (fence || heading || quote || !line.trim()) {
      flushParagraph(output, paragraph);
      if (fence) opening = fence[1];
      else if (heading || quote) {
        const part = element(heading ? "h" + heading[1].length : "blockquote");
        appendInline(part, heading ? heading[2] : quote[1]);
        output.append(part);
      }
    } else {
      paragraph.push(line);
    }
  }

  if (opening) appendCode(output, code);
  flushParagraph(output, paragraph);
  if (markdown.length > maxPreviewLength) {
    output.append(element("p", "长文预览仅显示开头，完整正文将在发布后显示。"));
  }
  target.append(output);
}
