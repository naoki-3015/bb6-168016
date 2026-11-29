Require Import Arith Lia.

(* NUM68X factored numeral identities (chunk 60). *)
Lemma NUM68X239 : 58702174 = 58702175 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
