(* ================================================================= *)
(* Phase 67: CASCADE67 segments CASCADE67bx. *)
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
               Grind35s Grind35g47.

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

Lemma CASCADE67bx : forall w,
  hsteps (HB [882755; 471325; 170513; 99576; 13612; 2517; 264; 35; 20; 0] 1393065 1 3 (repeat (1, 2) 5865860 ++ (18329192, 2) :: (1, 1) :: repeat (1, 2) 71045854 ++ (635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)
         (HB [882755; 471325; 170513; 99576; 13612; 2517; 264; 35; 20; 0] 7258925 1 11731723 ((18329192, 2) :: (1, 1) :: repeat (1, 2) 71045854 ++ (635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1).
Proof.
  intro w.
  rewrite S67rbx1.
  rewrite S67rbx2.
  (* step 2156: M pop12 (5865860,) *)
  apply (pop12 5865860 [882755; 471325; 170513; 99576; 13612; 2517; 264; 35; 20; 0] 1393065 3 ((18329192, 2) :: (1, 1) :: repeat (1, 2) 71045854 ++ (635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); exact S67rbx3.
Qed.

(* CASCADE67by: steps 2157-2163 of the CASCADE67 chain. *)
