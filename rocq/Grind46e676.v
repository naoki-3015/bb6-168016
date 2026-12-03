Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 623). *)
Lemma NUM78X3696 : 426248378 = 2 * 213124187 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
