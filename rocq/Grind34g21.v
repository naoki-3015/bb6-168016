(* ================================================================= *)
(* Phase 66: CASCADE66 segments CASCADE66ak. *)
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
               Grind34s Grind34g20.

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

Lemma CASCADE66ak : forall w,
  hsteps (HB [2924400; 256226; 44426; 5695; 2848; 203; 20] 5627580 1 4553404 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 23463602 ++ (306631537, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1)
         (HB [2924400; 256226; 44426; 5695; 2848; 203; 20] 5627581 1 4553406 ((1, 1) :: repeat (1, 2) 23463602 ++ (306631537, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1).
Proof.
  intro w.
  rewrite S66rak1.
  rewrite S66rak2.
  (* step 1117: M pop12 (1,) *)
  apply (pop12 1 [2924400; 256226; 44426; 5695; 2848; 203; 20] 5627580 4553404 ((1, 1) :: repeat (1, 2) 23463602 ++ (306631537, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1); exact S66rak3.
Qed.

(* CASCADE66al: steps 1118-1118 of the CASCADE66 chain. *)
