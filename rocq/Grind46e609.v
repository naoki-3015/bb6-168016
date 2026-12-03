Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 563). *)
Lemma NUM78X265 : 677535728 = 677535730 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
