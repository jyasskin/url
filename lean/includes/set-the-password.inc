<pre class="highlight" data-language="lean">/-- `set the password` (`#set-the-password`). -/
def setPassword (url : URLRecord) (password : String) : URLRecord :=
  { url with password := utf8PercentEncodeString password inUserinfoEncodeSet }
</pre>
