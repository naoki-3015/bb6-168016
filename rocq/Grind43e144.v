Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 228). *)
Lemma NUM75X731 : 637309046 = 637309048 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
