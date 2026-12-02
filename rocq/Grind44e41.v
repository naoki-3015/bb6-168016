Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 135). *)
Lemma NUM76X845 : 1600388727 = 1600388729 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
