(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78iq. *)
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
               Grind46g159.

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

Lemma CASCADE78iq : forall w,
  hsteps (HB [12462; 5159; 3025; 531; 287; 93; 50; 14; 5] 24782 1 14577 (repeat (1, 2) 368638 ++ (1483522, 2) :: (1, 1) :: repeat (1, 2) 3338300 ++ (2818269, 2) :: (1, 1) :: repeat (1, 2) 27391280 ++ (677569364, 2) :: (1, 1) :: repeat (1, 2) 1500824411 ++ (6069751667, 2) :: (1, 1) :: repeat (1, 2) 12484915004 ++ (11619363897, 2) :: (1, 1) :: repeat (1, 2) 116586680769 ++ (1942322597420, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [12462; 5159; 3025; 531; 287; 93; 50; 14; 5] 393420 1 751853 ((1483522, 2) :: (1, 1) :: repeat (1, 2) 3338300 ++ (2818269, 2) :: (1, 1) :: repeat (1, 2) 27391280 ++ (677569364, 2) :: (1, 1) :: repeat (1, 2) 1500824411 ++ (6069751667, 2) :: (1, 1) :: repeat (1, 2) 12484915004 ++ (11619363897, 2) :: (1, 1) :: repeat (1, 2) 116586680769 ++ (1942322597420, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  replace 393420 with (24782 + 368638)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 751853 with (14577 + 2 * 368638)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 6714: M pop12 (368638,) *)
  apply (pop12 368638 [12462; 5159; 3025; 531; 287; 93; 50; 14; 5] 24782 14577 ((1483522, 2) :: (1, 1) :: repeat (1, 2) 3338300 ++ (2818269, 2) :: (1, 1) :: repeat (1, 2) 27391280 ++ (677569364, 2) :: (1, 1) :: repeat (1, 2) 1500824411 ++ (6069751667, 2) :: (1, 1) :: repeat (1, 2) 12484915004 ++ (11619363897, 2) :: (1, 1) :: repeat (1, 2) 116586680769 ++ (1942322597420, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); closearith.
Qed.

(* CASCADE78ir: steps 6715-6721 of the CASCADE78 chain. *)
