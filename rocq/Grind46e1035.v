Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 947). *)
Lemma NUM78X1802 : 76714663 = 76714665 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
