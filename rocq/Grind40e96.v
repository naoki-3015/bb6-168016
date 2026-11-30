Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 185). *)
Lemma NUM72X1298 : 200913042 = 200913044 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
