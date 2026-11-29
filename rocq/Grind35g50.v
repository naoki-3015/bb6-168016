(* ================================================================= *)
(* Phase 67: CASCADE67 segments CASCADE67bz. *)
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
               Grind35s Grind35g49.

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

Lemma CASCADE67bz : forall w,
  hsteps (HB [11731723; 7258925; 882755; 471325; 170513; 99576; 13612; 2517; 264; 35; 20; 0] 18329191 1 3 (repeat (1, 2) 71045854 ++ (635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)
         (HB [11731723; 7258925; 882755; 471325; 170513; 99576; 13612; 2517; 264; 35; 20; 0] 89375045 1 142091711 ((635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1).
Proof.
  intro w.
  rewrite S67rbz1.
  rewrite S67rbz2.
  (* step 2164: M pop12 (71045854,) *)
  apply (pop12 71045854 [11731723; 7258925; 882755; 471325; 170513; 99576; 13612; 2517; 264; 35; 20; 0] 18329191 3 ((635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); exact S67rbz3.
Qed.

(* CASCADE67ca: steps 2165-2220 of the CASCADE67 chain. *)
