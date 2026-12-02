Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 277). *)
Lemma NUM76X548 : 124672740 = 2 * 2463870 + 119745000.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
