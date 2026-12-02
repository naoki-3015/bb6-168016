Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 240). *)
Lemma NUM76X123 : 170379586 = 170379588 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
