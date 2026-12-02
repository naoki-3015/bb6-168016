Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 176). *)
Lemma NUM76X825 : 513349520 = S 513349519.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
