package compiler.typing

import compiler.lang.Types.Type

enum HandlerContext {
  case InHandler(expectedResumeType: Type)
  case NotInHandler
}
