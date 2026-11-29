(* ================================================================= *)
(* Phase 67: CASCADE67 segments CASCADE67aw. *)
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
               Grind35e19 Grind35e20 Grind35e22 Grind35e24 Grind35e29 Grind35g31.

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

Lemma CASCADE67aw : forall w,
  hsteps (HB [48517; 25866; 3477; 449; 101; 53; 0] 220711 1 397087 ((525132, 2) :: (1, 1) :: repeat (1, 2) 2209254 ++ (8823503, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)
         (HB [397087; 220711; 48517; 25866; 3477; 449; 101; 53; 0] 525131 1 3 (repeat (1, 2) 2209254 ++ (8823503, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1).
Proof.
  intro w.
  (* step 1316: sTUP *)
  apply (hsteps_trans _ (HC [48517; 25866; 3477; 449; 101; 53; 0] 220711 397086 2 ((525130, 2) :: (1, 1) :: repeat (1, 2) 2209254 ++ (8823503, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X183.
    rewrite NUM67X184.
    apply (sTUP [48517; 25866; 3477; 449; 101; 53; 0] 220711 397087 525132 2 ((1, 1) :: repeat (1, 2) 2209254 ++ (8823503, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 1317: hGRIND_even 198541 *)
  apply (hsteps_trans _ (HB [48517; 25866; 3477; 449; 101; 53; 0] 220710 1 397086 ((2, 2) :: (525130, 2) :: (1, 1) :: repeat (1, 2) 2209254 ++ (8823503, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X185.
    rewrite NUM67X186.
    apply (hGRIND_even 198541 [48517; 25866; 3477; 449; 101; 53; 0] 220710 ((525130, 2) :: (1, 1) :: repeat (1, 2) 2209254 ++ (8823503, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 1318: P TUP2_1 *)
  apply (hsteps_trans _ (HC [220711; 48517; 25866; 3477; 449; 101; 53; 0] 397086 1 2 ((525128, 2) :: (1, 1) :: repeat (1, 2) 2209254 ++ (8823503, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X187.
    rewrite NUM67X188.
    rewrite NUM67X189.
    apply (sTUP2_1 [48517; 25866; 3477; 449; 101; 53; 0] 220710 397085 525130 ((1, 1) :: repeat (1, 2) 2209254 ++ (8823503, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 1319: P TDN *)
  apply (hsteps_trans _ (HB [220711; 48517; 25866; 3477; 449; 101; 53; 0] 397086 1 4 ((525128, 2) :: (1, 1) :: repeat (1, 2) 2209254 ++ (8823503, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    apply (sTDN [220711; 48517; 25866; 3477; 449; 101; 53; 0] 397086 ((525128, 2) :: (1, 1) :: repeat (1, 2) 2209254 ++ (8823503, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1).
  }
  (* step 1320: sTUP *)
  apply (hsteps_trans _ (HC [220711; 48517; 25866; 3477; 449; 101; 53; 0] 397086 3 2 ((525126, 2) :: (1, 1) :: repeat (1, 2) 2209254 ++ (8823503, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X190.
    apply (sTUP [220711; 48517; 25866; 3477; 449; 101; 53; 0] 397086 4 525128 2 ((1, 1) :: repeat (1, 2) 2209254 ++ (8823503, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 1321: CLEANG_even 262562 *)
  apply (hsteps_trans _ (HB [220711; 48517; 25866; 3477; 449; 101; 53; 0] 397086 1 525130 ((2, 2) :: (1, 1) :: repeat (1, 2) 2209254 ++ (8823503, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X191.
    rewrite NUM67X192.
    apply (CLEANG_even 262562 [220711; 48517; 25866; 3477; 449; 101; 53; 0] 397086 ((1, 1) :: repeat (1, 2) 2209254 ++ (8823503, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 1322: P TRANS2_1 *)
  rewrite NUM67X193.
  rewrite NUM67X194.
  rewrite NUM67X195.
  apply (sTRANS2_1 [220711; 48517; 25866; 3477; 449; 101; 53; 0] 397086 525129 1 (repeat (1, 2) 2209254 ++ (8823503, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
Qed.

(* CASCADE67ax: steps 1323-1323 of the CASCADE67 chain. *)
