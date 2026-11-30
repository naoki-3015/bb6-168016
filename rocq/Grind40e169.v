Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 250). *)
Lemma NUM72X1269 : 47324645 = 47324647 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
