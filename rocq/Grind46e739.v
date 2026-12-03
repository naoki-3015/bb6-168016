Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 680). *)
Lemma NUM78X719 : 286475048 = 286475050 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
