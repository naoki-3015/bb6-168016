Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 175). *)
Lemma NUM76X428 : 526411772 = 2 * 263205885 + 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
