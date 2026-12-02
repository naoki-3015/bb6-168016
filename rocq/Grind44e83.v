Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 173). *)
Lemma NUM76X426 : 526411774 = 526411776 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
