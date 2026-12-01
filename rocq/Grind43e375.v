Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 436). *)
Lemma NUM75X1861 : 86341245 = 86341247 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
