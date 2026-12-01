Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 220). *)
Lemma NUM75X62 : 683346291 = 683346293 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
