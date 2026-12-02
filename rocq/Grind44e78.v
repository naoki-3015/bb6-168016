Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 169). *)
Lemma NUM76X431 : 526411777 = S (S 526411775).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
