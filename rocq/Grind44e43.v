Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 137). *)
Lemma NUM76X851 : 1600388723 = 1600388725 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
