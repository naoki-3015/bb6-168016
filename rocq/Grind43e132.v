Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 217). *)
Lemma NUM75X1581 : 705403267 = 705403269 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
