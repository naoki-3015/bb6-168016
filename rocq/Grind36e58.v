Require Import Arith Lia.

(* NUM68X factored numeral identities (chunk 61). *)
Lemma NUM68X241 : 58702174 = 2 * 29351085 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
