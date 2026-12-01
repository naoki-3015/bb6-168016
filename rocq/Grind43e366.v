Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 428). *)
Lemma NUM75X252 : 88920238 = 88920240 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
