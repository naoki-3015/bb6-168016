Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 325). *)
Lemma NUM75X1406 : 171492352 = 171492354 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
