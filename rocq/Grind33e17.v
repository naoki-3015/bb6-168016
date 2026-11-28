Require Import Arith Lia.

(* NUM65X factored numeral identities (chunk 6). *)
Lemma NUM65X18 : 1043013386 = 2 * 521506690 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
