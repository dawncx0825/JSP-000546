import JSP546.HighCore
namespace JSP546.High
set_option maxHeartbeats 1000000000
set_option maxRecDepth 8000
theorem check10P5 : check 10 5 = true := by decide +kernel
#print axioms check10P5
end JSP546.High
