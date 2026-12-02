Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 241). *)
Lemma NUM76X124 : 170379586 = 2 * 8433538 + 153512510.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
