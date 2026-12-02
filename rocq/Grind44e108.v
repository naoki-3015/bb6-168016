Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 196). *)
Lemma NUM76X869 : 321101865 = 2 * 9544512 + 302012841.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
