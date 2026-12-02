Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 205). *)
Lemma NUM76X957 : 302012835 = 302012837 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
