(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78sn. *)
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
               Grind46s Grind46g327.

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

Lemma CASCADE78sn : forall w,
  hsteps (HB [2464899; 546139; 341589; 45149; 24596; 3049; 448; 101; 53; 0] 4333902 1 5050864 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 25396270 ++ (25922125, 2) :: (1, 1) :: repeat (1, 2) 190527760 ++ (777332044, 2) :: (1, 1) :: repeat (1, 2) 2473368558 ++ (13469150690, 2) :: (1, 1) :: repeat (1, 2) 38389245592 ++ (27868048285, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [2464899; 546139; 341589; 45149; 24596; 3049; 448; 101; 53; 0] 4333903 1 5050866 ((1, 1) :: repeat (1, 2) 25396270 ++ (25922125, 2) :: (1, 1) :: repeat (1, 2) 190527760 ++ (777332044, 2) :: (1, 1) :: repeat (1, 2) 2473368558 ++ (13469150690, 2) :: (1, 1) :: repeat (1, 2) 38389245592 ++ (27868048285, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  rewrite S78rsn1.
  rewrite S78rsn2.
  (* step 13411: M pop12 (1,) *)
  apply (pop12 1 [2464899; 546139; 341589; 45149; 24596; 3049; 448; 101; 53; 0] 4333902 5050864 ((1, 1) :: repeat (1, 2) 25396270 ++ (25922125, 2) :: (1, 1) :: repeat (1, 2) 190527760 ++ (777332044, 2) :: (1, 1) :: repeat (1, 2) 2473368558 ++ (13469150690, 2) :: (1, 1) :: repeat (1, 2) 38389245592 ++ (27868048285, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); exact S78rsn3.
Qed.

(* CASCADE78so: steps 13412-13412 of the CASCADE78 chain. *)
