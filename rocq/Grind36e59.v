Require Import Arith Lia.

(* NUM68X factored numeral identities (chunk 62). *)
Lemma NUM68X243 : 58702174 = S 58702173.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
