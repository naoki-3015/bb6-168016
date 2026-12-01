Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 438). *)
Lemma NUM75X1867 : 86341241 = 86341243 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
