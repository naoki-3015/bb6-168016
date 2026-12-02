Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 125). *)
Lemma NUM76X347 : 1979593642 = S 1979593641.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
