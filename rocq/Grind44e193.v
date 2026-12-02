Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 272). *)
Lemma NUM76X519 : 126740798 = 126740800 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
