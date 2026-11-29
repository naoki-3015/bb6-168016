Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 140). *)
Lemma NUM69X421 : 74020236 = 2 * 37010114 + 8.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
