Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 458). *)
Lemma NUM78X755 : 1084211910 = 1084211911 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
