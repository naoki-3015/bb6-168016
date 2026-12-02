Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 203). *)
Lemma NUM76X951 : 302012839 = 302012841 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
