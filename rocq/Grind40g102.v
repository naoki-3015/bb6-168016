(* ================================================================= *)
(* Phase 72: CASCADE72 segments CASCADE72fk. *)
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
               Grind40s Grind40g101.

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

Lemma CASCADE72fk : forall w,
  hsteps (HB [1700203; 892818; 73646; 10176; 2007; 1229; 165; 110; 19; 0] 66785 1 3 (repeat (1, 2) 3733941 ++ (16534381, 2) :: (1, 1) :: repeat (1, 2) 38418319 ++ (476269115, 2) :: (1, 1) :: repeat (1, 2) 1100922964 ++ (242752935, 2) :: (1, 1) :: repeat (1, 2) 5452135410 ++ (10840418230, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1)
         (HB [1700203; 892818; 73646; 10176; 2007; 1229; 165; 110; 19; 0] 3800726 1 7467885 ((16534381, 2) :: (1, 1) :: repeat (1, 2) 38418319 ++ (476269115, 2) :: (1, 1) :: repeat (1, 2) 1100922964 ++ (242752935, 2) :: (1, 1) :: repeat (1, 2) 5452135410 ++ (10840418230, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1).
Proof.
  intro w.
  rewrite S72rfk1.
  rewrite S72rfk2.
  (* step 4737: M pop12 (3733941,) *)
  apply (pop12 3733941 [1700203; 892818; 73646; 10176; 2007; 1229; 165; 110; 19; 0] 66785 3 ((16534381, 2) :: (1, 1) :: repeat (1, 2) 38418319 ++ (476269115, 2) :: (1, 1) :: repeat (1, 2) 1100922964 ++ (242752935, 2) :: (1, 1) :: repeat (1, 2) 5452135410 ++ (10840418230, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1); exact S72rfk3.
Qed.

(* CASCADE72fl: steps 4738-4793 of the CASCADE72 chain. *)
