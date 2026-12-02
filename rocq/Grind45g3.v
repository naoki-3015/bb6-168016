(* ================================================================= *)
(* Phase 77: CASCADE77 segments CASCADE77d. *)
(* ================================================================= *)

Require Import List Bool Arith Lia ZArith.
Import ListNotations.
Require Import TM Sections Mirror TokenPass Recoord Era Esc Dev
               Grind Grind2 Grind3 Grind4 Grind5 Grind6 Grind7 Grind8
               Grind9 Grind10 Grind11 Grind12 Grind13 Grind14 Grind15
               Grind16 Grind17 Grind18 Grind19 Grind20 Grind21 Grind22
               Grind23 Grind24 Grind25 Grind26 Grind26a Grind26b
               Grind26c Grind26d Grind26e Grind26f Grind26g Grind27a
               Grind27b Grind27c Grind27d Grind27e Grind27f Grind27g
               Grind45s Grind45g2.

(* Section equality: componentwise, arithmetic leaves by lia.      *)
Ltac sec_eq :=
  repeat (first [ solve [reflexivity] | solve [lia] | f_equal ]).

(* Closed-numeral arithmetic: literals >= 7426 are parsed as       *)
(* Nat.of_num_uint atoms, which lia cannot relate to variables;    *)
(* for purely closed <= goals the boolean check decides them.      *)
Ltac closearith :=
  first [ lia
        | cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc];
          try (rewrite !Nat.tail_mul_spec); nia ].

Lemma CASCADE77d : forall w,
  hsteps (HB [116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 215795944657 1 3 (repeat (1, 2) 1959700014303 ++ (7765314020470, 2) :: (1, 1) :: repeat (1, 2) 18687013175382 ++ w) 1)
         (HB [116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 2175495958960 1 3919400028609 ((7765314020470, 2) :: (1, 1) :: repeat (1, 2) 18687013175382 ++ w) 1).
Proof.
  intro w.
  rewrite S77rd1.
  rewrite S77rd2.
  (* step 22: M pop12 (1959700014303,) *)
  apply (pop12 1959700014303 [116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 215795944657 3 ((7765314020470, 2) :: (1, 1) :: repeat (1, 2) 18687013175382 ++ w) 1); exact S77rd3.
Qed.

(* CASCADE77e: steps 23-29 of the CASCADE77 chain. *)
