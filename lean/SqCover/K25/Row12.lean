import SqCheck.Data25
namespace SqCover
set_option maxHeartbeats 0 in
theorem row25_12 : checkRow T25 noSkip 200 12 = true := by native_decide
end SqCover
