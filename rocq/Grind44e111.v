Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 199). *)
Lemma NUM76X1133 : 304025061 = 304025063 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
