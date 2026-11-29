Require Import Arith Lia.

(* NUM68X factored numeral identities (chunk 53). *)
Lemma NUM68X247 : 138786227 = 2 * 58702174 + 21381879.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
