Require Import Arith Lia.

(* NUM67X factored numeral identities (chunk 66). *)
Lemma NUM67X384 : 65911593 = 65911595 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
