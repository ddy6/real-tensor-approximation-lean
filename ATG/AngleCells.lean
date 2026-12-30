import ATG.AngleRat

/-! Each endpoint is reduced by the kernel. The concatenation
theorem forces adjacent intervals to meet. -/
namespace ATG.Angle

set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

private theorem cell0 : boxQ 0.5 0.5014 0.586712 0.587488 0.413516 0.412291 0.560082 0.44068 0.439112 := by
  decide +kernel

private theorem cell1 : boxQ 0.5014 0.5028 0.585934 0.588266 0.414748 0.411073 0.560048 0.442242 0.437538 := by
  decide +kernel

private theorem cell2 : boxQ 0.5028 0.5043 0.58513 0.58907 0.416024 0.409812 0.560011 0.443858 0.435906 := by
  decide +kernel

private theorem cell3 : boxQ 0.5043 0.5059 0.58427 0.58993 0.417388 0.408463 0.559972 0.445586 0.434162 := by
  decide +kernel

private theorem cell4 : boxQ 0.5059 0.5076 0.583354 0.590846 0.41884 0.407028 0.559931 0.447426 0.432306 := by
  decide +kernel

private theorem cell5 : boxQ 0.5076 0.5095 0.582355 0.591845 0.420424 0.405462 0.559886 0.449433 0.430281 := by
  decide +kernel

private theorem cell6 : boxQ 0.5095 0.5116 0.581245 0.592955 0.422184 0.403722 0.559836 0.451663 0.428031 := by
  decide +kernel

private theorem cell7 : boxQ 0.5116 0.514 0.579996 0.594204 0.424164 0.401764 0.55978 0.454172 0.4255 := by
  decide +kernel

private theorem cell8 : boxQ 0.514 0.5167 0.578581 0.595619 0.426408 0.399546 0.559716 0.457015 0.422631 := by
  decide +kernel

private theorem cell9 : boxQ 0.5167 0.5198 0.576971 0.597229 0.42896 0.397022 0.559644 0.460249 0.419369 := by
  decide +kernel

private theorem cell10 : boxQ 0.5198 0.5233 0.575132 0.59906 0.43188 0.394175 0.559507 0.463897 0.415641 := by
  decide +kernel

private theorem cell11 : boxQ 0.5233 0.5274 0.573004 0.601169 0.435262 0.390926 0.559279 0.468058 0.411328 := by
  decide +kernel

private theorem cell12 : boxQ 0.5274 0.5322 0.570512 0.603639 0.439222 0.387121 0.559012 0.472931 0.406277 := by
  decide +kernel

private theorem cell13 : boxQ 0.5322 0.5378 0.5676 0.606525 0.44385 0.382675 0.5587 0.478625 0.400375 := by
  decide +kernel

private theorem cell14 : boxQ 0.5378 0.5443 0.564212 0.609888 0.449245 0.377508 0.55829 0.485239 0.393508 := by
  decide +kernel

private theorem cell15 : boxQ 0.5443 0.5518 0.560292 0.613808 0.455545 0.371558 0.557555 0.492834 0.385563 := by
  decide +kernel

private theorem cell16 : boxQ 0.5518 0.5605 0.555756 0.618344 0.462835 0.364672 0.556704 0.501623 0.37637 := by
  decide +kernel

private theorem cell17 : boxQ 0.5605 0.5707 0.550436 0.623636 0.471424 0.356724 0.555432 0.511792 0.365644 := by
  decide +kernel

private theorem cell18 : boxQ 0.5707 0.5826 0.544193 0.629824 0.481535 0.347497 0.553719 0.523616 0.353102 := by
  decide +kernel

private theorem cell19 : boxQ 0.5826 0.5964 0.536838 0.637068 0.493435 0.336815 0.551252 0.53727 0.338612 := by
  decide +kernel

private theorem cell20 : boxQ 0.5964 0.6123 0.528277 0.645501 0.507289 0.324511 0.547947 0.552946 0.321928 := by
  decide +kernel

private theorem cell21 : boxQ 0.6123 0.6305 0.518367 0.655312 0.523337 0.310459 0.543359 0.570742 0.30286 := by
  decide +kernel

private theorem cell22 : boxQ 0.6305 0.6514 0.506725 0.666665 0.542026 0.294535 0.537153 0.590869 0.281364 := by
  decide +kernel

private theorem cell23 : boxQ 0.6514 0.6751 0.493201 0.679966 0.563801 0.276584 0.528802 0.613566 0.257122 := by
  decide +kernel

private theorem cell24 : boxQ 0.6751 0.7016 0.477598 0.695277 0.588692 0.25642 0.51755 0.638666 0.230432 := by
  decide +kernel

private theorem cell25 : boxQ 0.7016 0.7301 0.459818 0.712565 0.616567 0.234578 0.503182 0.665574 0.201874 := by
  decide +kernel

private theorem cell26 : boxQ 0.7301 0.7574 0.440956 0.73095 0.645475 0.212538 0.48625 0.692481 0.173925 := by
  decide +kernel

private theorem cell27 : boxQ 0.7574 0.781 0.422784 0.748532 0.67259 0.192478 0.468392 0.716648 0.14926 := by
  decide +kernel

private theorem cell28 : boxQ 0.781 0.8012 0.406408 0.764414 0.69641 0.175286 0.451354 0.737234 0.128844 := by
  decide +kernel

private theorem cell29 : boxQ 0.8012 0.8187 0.39154 0.778711 0.717344 0.16044 0.435195 0.754953 0.111944 := by
  decide +kernel

private theorem cell30 : boxQ 0.8187 0.8344 0.3778 0.791871 0.736132 0.147326 0.419781 0.770557 0.097565 := by
  decide +kernel

private theorem cell31 : boxQ 0.8344 0.85 0.364287 0.804814 0.754185 0.134951 0.404235 0.785312 0.084451 := by
  decide +kernel

private theorem cell32 : boxQ 0.85 0.8651 0.350242 0.818168 0.772221 0.122748 0.387734 0.800048 0.072248 := by
  decide +kernel

private theorem cell33 : boxQ 0.8651 0.8768 0.337214 0.830538 0.788404 0.11204 0.372124 0.813186 0.062142 := by
  decide +kernel

private theorem cell34 : boxQ 0.8768 0.8862 0.326672 0.840508 0.801282 0.103578 0.359428 0.823638 0.05438 := by
  decide +kernel

private theorem cell35 : boxQ 0.8862 0.8938 0.31745 0.84905 0.81195 0.09665 0.34825 0.83235 0.0486 := by
  decide +kernel

private theorem cell36 : boxQ 0.8938 0.9002 0.309855 0.856085 0.820735 0.090945 0.339045 0.839525 0.04384 := by
  decide +kernel

private theorem cell37 : boxQ 0.9002 0.9057 0.30303 0.862345 0.828364 0.086066 0.330764 0.845801 0.039986 := by
  decide +kernel

private theorem cell38 : boxQ 0.9057 0.9104 0.29686 0.867955 0.835046 0.081859 0.323266 0.851334 0.036849 := by
  decide +kernel

private theorem cell39 : boxQ 0.9104 0.9145 0.291536 0.872795 0.84081 0.078229 0.316798 0.856108 0.034143 := by
  decide +kernel

private theorem cell40 : boxQ 0.9145 0.9182 0.286816 0.877085 0.845918 0.075011 0.311066 0.86034 0.031745 := by
  decide +kernel

private theorem cell41 : boxQ 0.9182 0.9216 0.282521 0.88099 0.850569 0.072082 0.305847 0.864192 0.029562 := by
  decide +kernel

private theorem cell42 : boxQ 0.9216 0.9245 0.27813 0.88479 0.854924 0.069408 0.300561 0.867868 0.027884 := by
  decide +kernel

private theorem cell43 : boxQ 0.9245 0.9271 0.27428 0.888118 0.858733 0.06707 0.295927 0.871086 0.026426 := by
  decide +kernel

private theorem cell44 : boxQ 0.9271 0.9294 0.27085 0.891082 0.862126 0.064988 0.291799 0.873952 0.025128 := by
  decide +kernel

private theorem cell45 : boxQ 0.9294 0.9315 0.26777 0.893744 0.865173 0.063118 0.288092 0.876526 0.023962 := by
  decide +kernel

private theorem cell46 : boxQ 0.9315 0.9334 0.26497 0.896164 0.867943 0.061418 0.284722 0.878866 0.022902 := by
  decide +kernel

private theorem cell47 : boxQ 0.9334 0.9352 0.26238 0.898403 0.870506 0.059845 0.281604 0.881031 0.021921 := by
  decide +kernel

private theorem cell48 : boxQ 0.9352 0.9369 0.25993 0.90052 0.872929 0.058358 0.278656 0.883078 0.020994 := by
  decide +kernel

private theorem cell49 : boxQ 0.9369 0.9385 0.25762 0.902517 0.875214 0.056955 0.275876 0.885009 0.020119 := by
  decide +kernel

private theorem cell50 : boxQ 0.9385 0.94 0.25545 0.904392 0.877361 0.055638 0.273264 0.886822 0.019298 := by
  decide +kernel

theorem cover_main : Covers 0.5 0.94 :=
  (cover_join
    (cover_join
    (cover_join
    (cover_join
    (cover_join
    (cover_leaf cell0) (cover_join
    (cover_leaf cell1) (cover_leaf cell2))) (cover_join
    (cover_leaf cell3) (cover_join
    (cover_leaf cell4) (cover_leaf cell5)))) (cover_join
    (cover_join
    (cover_leaf cell6) (cover_join
    (cover_leaf cell7) (cover_leaf cell8))) (cover_join
    (cover_leaf cell9) (cover_join
    (cover_leaf cell10) (cover_leaf cell11))))) (cover_join
    (cover_join
    (cover_join
    (cover_leaf cell12) (cover_join
    (cover_leaf cell13) (cover_leaf cell14))) (cover_join
    (cover_leaf cell15) (cover_join
    (cover_leaf cell16) (cover_leaf cell17)))) (cover_join
    (cover_join
    (cover_leaf cell18) (cover_join
    (cover_leaf cell19) (cover_leaf cell20))) (cover_join
    (cover_join
    (cover_leaf cell21) (cover_leaf cell22)) (cover_join
    (cover_leaf cell23) (cover_leaf cell24)))))) (cover_join
    (cover_join
    (cover_join
    (cover_join
    (cover_leaf cell25) (cover_join
    (cover_leaf cell26) (cover_leaf cell27))) (cover_join
    (cover_leaf cell28) (cover_join
    (cover_leaf cell29) (cover_leaf cell30)))) (cover_join
    (cover_join
    (cover_leaf cell31) (cover_join
    (cover_leaf cell32) (cover_leaf cell33))) (cover_join
    (cover_join
    (cover_leaf cell34) (cover_leaf cell35)) (cover_join
    (cover_leaf cell36) (cover_leaf cell37))))) (cover_join
    (cover_join
    (cover_join
    (cover_leaf cell38) (cover_join
    (cover_leaf cell39) (cover_leaf cell40))) (cover_join
    (cover_leaf cell41) (cover_join
    (cover_leaf cell42) (cover_leaf cell43)))) (cover_join
    (cover_join
    (cover_leaf cell44) (cover_join
    (cover_leaf cell45) (cover_leaf cell46))) (cover_join
    (cover_join
    (cover_leaf cell47) (cover_leaf cell48)) (cover_join
    (cover_leaf cell49) (cover_leaf cell50)))))))

end ATG.Angle
