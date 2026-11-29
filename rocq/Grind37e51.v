Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 144). *)
Lemma NUM69X420 : 74020231 = 2 * 37010114 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
