Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 231). *)
Lemma NUM75X1099 : 620152251 = 620152250 + 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
