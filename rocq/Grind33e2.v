Require Import Arith Lia.

(* NUM65X factored numeral identities (chunk 10). *)
Lemma NUM65X17 : 1043013382 = 2 * 521506690 + 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
