function Link(link)
  local path = link.target:match("^%.%./(.+)$")
  if path then
    link.target = "https://github.com/Brian141421/BDdGLeanFormalization-release/blob/v1.0.1/" .. path
  end
  return link
end

function Str(str)
  if str.text == "∎" then
    return pandoc.Math("InlineMath", "\\blacksquare")
  end
  return str
end

function Code(code)
  if #code.text >= 16 and code.text:match("^[%w_./-]+$") then
    return pandoc.RawInline("latex", "\\path{" .. code.text .. "}")
  end
  return code
end
