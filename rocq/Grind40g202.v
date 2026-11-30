(* ================================================================= *)
(* Phase 72: CASCADE72 segments CASCADE72li. *)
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
               Grind40s Grind40g201.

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

Lemma CASCADE72li : forall w,
  hsteps (HB [90915; 9050; 203; 20] 562864 1 850683 (repeat (1, 2) 2930021 ++ (14742754, 2) :: (1, 1) :: repeat (1, 2) 30366389 ++ (47324647, 2) :: (1, 1) :: repeat (1, 2) 184408056 ++ (686837869, 2) :: (1, 1) :: repeat (1, 2) 2590822304 ++ (200913046, 2) :: (1, 1) :: repeat (1, 2) 11147023757 ++ (41011264838, 2) :: (1, 1) :: repeat (1, 2) 104929788254 ++ (6976011099, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1)
         (HB [90915; 9050; 203; 20] 3492885 1 6710725 ((14742754, 2) :: (1, 1) :: repeat (1, 2) 30366389 ++ (47324647, 2) :: (1, 1) :: repeat (1, 2) 184408056 ++ (686837869, 2) :: (1, 1) :: repeat (1, 2) 2590822304 ++ (200913046, 2) :: (1, 1) :: repeat (1, 2) 11147023757 ++ (41011264838, 2) :: (1, 1) :: repeat (1, 2) 104929788254 ++ (6976011099, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1).
Proof.
  intro w.
  rewrite S72rli1.
  rewrite S72rli2.
  (* step 8898: M pop12 (2930021,) *)
  apply (pop12 2930021 [90915; 9050; 203; 20] 562864 850683 ((14742754, 2) :: (1, 1) :: repeat (1, 2) 30366389 ++ (47324647, 2) :: (1, 1) :: repeat (1, 2) 184408056 ++ (686837869, 2) :: (1, 1) :: repeat (1, 2) 2590822304 ++ (200913046, 2) :: (1, 1) :: repeat (1, 2) 11147023757 ++ (41011264838, 2) :: (1, 1) :: repeat (1, 2) 104929788254 ++ (6976011099, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1); exact S72rli3.
Qed.

(* CASCADE72lj: steps 8899-8954 of the CASCADE72 chain. *)
