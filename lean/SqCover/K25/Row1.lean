import SqCheck.Data25
namespace SqCover
set_option maxHeartbeats 0 in
theorem row25_1 : checkRow T25 noSkip 200 1 = true := by native_decide
end SqCover
