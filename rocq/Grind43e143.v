Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 227). *)
Lemma NUM75X726 : 637309048 = 637309050 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
