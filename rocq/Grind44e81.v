Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 171). *)
Lemma NUM76X429 : 526411776 = 2 * 263205885 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
