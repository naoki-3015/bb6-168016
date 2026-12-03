Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 411). *)
Lemma NUM78X786 : 1500824410 = 2 * 750412203 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
